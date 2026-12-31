import FictionetEngineDhcp.Groups.server_places_Found
import Library
import DhcpEngine.Lemmas.Server.Lib
import FictionetEngineDhcp.Groups.server_places_mark
import FictionetEngineDhcp.Groups.server_upkeep_State_mark

/-! # `upkeep::State::mark`, the one place proofs read it

`upkeep.Server.mark a m`: borrows `self.places` mutably, runs
`places::mark`, and writes the result back, changing only `arenas.places`.

Form: one outcome (`marked`). `mark_effect` states a run as `MarkUpkeepRun`
and is the only proof that unfolds `server.upkeep.State.mark`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerUpkeep

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `upkeep::State::mark`. -/
inductive MarkUpkeepRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (a : U32) (m : server.places.Mark) : server.State M B O D Pl J Po Va Pa Cl Cs Su → Prop
  | marked {pl pl' : Slice server.places.Place} {back : Slice server.places.Place → Pl}
      (view : inst.coreconvertAsMutSelf_PlacesSlicePlaceInst.as_mut s.places = ok (pl, back))
      (step : server.places.mark pl config.pools s.heads a m = ok pl') :
      MarkUpkeepRun inst s config a m { s with places := back pl' }

theorem MarkUpkeepRun.det {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    {s : server.State M B O D Pl J Po Va Pa Cl Cs Su} {config : server.config.Config}
    {a : U32} {m : server.places.Mark} {r1 r2 : server.State M B O D Pl J Po Va Pa Cl Cs Su}
    (h1 : MarkUpkeepRun inst s config a m r1) (h2 : MarkUpkeepRun inst s config a m r2) : r1 = r2 :=
        by
  match h1, h2 with
  | .marked (view := v1) (step := s1) .., .marked (view := v2) (step := s2) .. =>
    obtain ⟨hpl, hb⟩ := Prod.mk.inj (Library.ok_inj (v1.symm.trans v2))
    subst hpl hb
    cases Library.ok_inj (s1.symm.trans s2)
    rfl

/-- The effect lemma of `upkeep::State::mark`. -/
theorem mark_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (a : U32) (m : server.places.Mark) (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    server.upkeep.State.mark inst s config a m = ok s' ↔ MarkUpkeepRun inst s config a m s' := by
  unfold server.upkeep.State.mark
  constructor
  · intro h
    obtain ⟨⟨pl, back⟩, hmut, h⟩ := Library.bind_eq_ok.1 h
    obtain ⟨pl', hm, h⟩ := Library.bind_eq_ok.1 h
    cases Library.ok_inj h
    exact .marked hmut hm
  · intro hr
    match hr with
    | .marked (view := hmut) (step := hm) .. =>
      rw [bind_pair _ _ _ _ hmut, hm, bind_ok]

end DhcpServerUpkeep
