import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.server_places_Found
import Library
import FictionetEngineDhcp.Groups.server_places_mark
import FictionetEngineDhcp.Groups.server_upkeep_State_mark
import FictionetEngineDhcp.Groups.server_upkeep_State_unmark_recorded

/-! # `upkeep::State::unmark_recorded`, the one place proofs read it

`upkeep.Server.unmark_recorded row`: reads binding `row` and marks its address
with `Unrecorded`.

Form: one outcome (`unmarked`). `unmark_recorded_effect` states a run as
`UnmarkRecordedRun` and is the only proof that unfolds
`server.upkeep.State.unmark_recorded`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerUpkeep

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `upkeep::State::unmark_recorded`. -/
inductive UnmarkRecordedRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (row : Usize) : server.State M B O D Pl J Po Va Pa Cl Cs Su → Prop
  | unmarked {sb : Slice server.Binding} {b : server.Binding}
      {s' : server.State M B O D Pl J Po Va Pa Cl Cs Su}
      (view : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref s.bindings = ok sb)
      (at_row : Slice.index_usize sb row = ok b)
      (marked : server.upkeep.State.mark inst s config (num b.address) .Unrecorded = ok s') :
      UnmarkRecordedRun inst s config row s'

theorem UnmarkRecordedRun.det {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    {s : server.State M B O D Pl J Po Va Pa Cl Cs Su} {config : server.config.Config}
    {row : Usize} {r1 r2 : server.State M B O D Pl J Po Va Pa Cl Cs Su}
    (h1 : UnmarkRecordedRun inst s config row r1) (h2 : UnmarkRecordedRun inst s config row r2) : r1
        = r2 := by
  match h1, h2 with
  | .unmarked (view := v1) (at_row := a1) (marked := m1) ..,
    .unmarked (view := v2) (at_row := a2) (marked := m2) .. =>
    cases Library.ok_inj (v1.symm.trans v2)
    cases Library.ok_inj (a1.symm.trans a2)
    exact Library.ok_inj (m1.symm.trans m2)

/-- The effect lemma of `upkeep::State::unmark_recorded`. -/
theorem unmark_recorded_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (row : Usize) (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    server.upkeep.State.unmark_recorded inst s config row = ok s' ↔
      UnmarkRecordedRun inst s config row s' := by
  unfold server.upkeep.State.unmark_recorded
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  constructor
  · intro h
    obtain ⟨sb, hv, h⟩ := Library.bind_eq_ok.1 h
    obtain ⟨b, hb, h⟩ := Library.bind_eq_ok.1 h
    exact .unmarked hv hb h
  · intro hr
    match hr with
    | .unmarked (view := hv) (at_row := hb) (marked := hm) .. =>
      rw [hv, bind_ok, hb, bind_ok, hm]

end DhcpServerUpkeep
