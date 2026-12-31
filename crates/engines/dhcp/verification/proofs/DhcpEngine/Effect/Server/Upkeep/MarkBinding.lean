import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.server_places_Found
import Library
import FictionetEngineDhcp.Groups.server_places_mark
import FictionetEngineDhcp.Groups.server_upkeep_State_mark
import FictionetEngineDhcp.Groups.server_upkeep_State_mark_binding

/-! # `upkeep::State::mark_binding`, the one place proofs read it

`upkeep.Server.mark_binding binding`: marks `binding.address` as `Recorded`
and, when `binding` is active at `now_s`, also as `Live`.

Form: two outcomes (`live` / `inactive`). `mark_binding_effect` states a run
as `MarkBindingRun` and is the only proof that unfolds
`server.upkeep.State.mark_binding`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerUpkeep

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `upkeep::State::mark_binding`. -/
inductive MarkBindingRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (b : server.Binding) : server.State M B O D Pl J Po Va Pa Cl Cs Su → Prop
  | live {s1 s2 : server.State M B O D Pl J Po Va Pa Cl Cs Su} {now_s : U64}
      (recorded : server.upkeep.State.mark inst s config (num b.address) .Recorded = ok s1)
      (clock : server.receive.State.now_s inst s1 = ok now_s)
      (is_live : server.table.active b now_s = ok true)
      (marked_live : server.upkeep.State.mark inst s1 config (num b.address) .Live = ok s2) :
      MarkBindingRun inst s config b s2
  | inactive {s1 : server.State M B O D Pl J Po Va Pa Cl Cs Su} {now_s : U64}
      (recorded : server.upkeep.State.mark inst s config (num b.address) .Recorded = ok s1)
      (clock : server.receive.State.now_s inst s1 = ok now_s)
      (not_live : server.table.active b now_s = ok false) :
      MarkBindingRun inst s config b s1

theorem MarkBindingRun.det {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    {s : server.State M B O D Pl J Po Va Pa Cl Cs Su} {config : server.config.Config}
    {b : server.Binding} {r1 r2 : server.State M B O D Pl J Po Va Pa Cl Cs Su}
    (h1 : MarkBindingRun inst s config b r1) (h2 : MarkBindingRun inst s config b r2) : r1 = r2 :=
        by
  match h1, h2 with
  | .live (recorded := rec1) (marked_live := ml1) ..,
    .live (recorded := rec2) (marked_live := ml2) .. =>
    cases Library.ok_inj (rec1.symm.trans rec2)
    exact Library.ok_inj (ml1.symm.trans ml2)
  | .live (recorded := rec1) (clock := c1) (is_live := l1) ..,
    .inactive (recorded := rec2) (clock := c2) (not_live := l2) .. =>
    cases Library.ok_inj (rec1.symm.trans rec2)
    cases Library.ok_inj (c1.symm.trans c2)
    cases Library.ok_inj (l1.symm.trans l2)
  | .inactive (recorded := rec1) (clock := c1) (not_live := l1) ..,
    .live (recorded := rec2) (clock := c2) (is_live := l2) .. =>
    cases Library.ok_inj (rec1.symm.trans rec2)
    cases Library.ok_inj (c1.symm.trans c2)
    cases Library.ok_inj (l1.symm.trans l2)
  | .inactive (recorded := rec1) .., .inactive (recorded := rec2) .. =>
    exact Library.ok_inj (rec1.symm.trans rec2)

/-- The effect lemma of `upkeep::State::mark_binding`. -/
theorem mark_binding_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (b : server.Binding) (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    server.upkeep.State.mark_binding inst s config b = ok s' ↔ MarkBindingRun inst s config b s' :=
        by
  unfold server.upkeep.State.mark_binding
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  constructor
  · intro h
    obtain ⟨s1, h1, h⟩ := Library.bind_eq_ok.1 h
    obtain ⟨ns, hns, h⟩ := Library.bind_eq_ok.1 h
    obtain ⟨act, hact, h⟩ := Library.bind_eq_ok.1 h
    cases act with
    | true => exact .live h1 hns hact h
    | false =>
      cases Library.ok_inj h
      exact .inactive h1 hns hact
  · intro hr
    match hr with
    | .live (recorded := h1) (clock := hns) (is_live := hact) (marked_live := h2) .. =>
      rw [h1, bind_ok, hns, bind_ok, hact, bind_ok]; exact h2
    | .inactive (recorded := h1) (clock := hns) (not_live := hact) .. =>
      rw [h1, bind_ok, hns, bind_ok, hact, bind_ok]; rfl

end DhcpServerUpkeep
