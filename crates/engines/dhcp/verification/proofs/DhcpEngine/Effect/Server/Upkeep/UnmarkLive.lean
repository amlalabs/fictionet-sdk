import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.server_places_Found
import Library
import FictionetEngineDhcp.Groups.server_places_mark
import FictionetEngineDhcp.Groups.server_upkeep_Server_mark
import FictionetEngineDhcp.Groups.server_upkeep_Server_unmark_live

/-! # `upkeep::Server::unmark_live`, the one place proofs read it

`upkeep.Server.unmark_live row`: reads binding `row` and, when it is active at
`now_s`, marks its address with `Unlive`.

Form: two outcomes (`live` / `inactive`). `unmark_live_effect` states a run as
`UnmarkLiveRun` and is the only proof that unfolds
`server.upkeep.Server.unmark_live`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerUpkeep

variable {M B O D Pl J : Type}

/-- A run of `upkeep::Server::unmark_live`. -/
inductive UnmarkLiveRun (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (row : Usize) : server.Server M B O D Pl J → Prop
  | live {sb : Slice server.Binding} {b : server.Binding} {now_s : U64}
      {s' : server.Server M B O D Pl J}
      (view : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref s.arenas.bindings = ok sb)
      (at_row : Slice.index_usize sb row = ok b)
      (clock : server.receive.Server.now_s inst s = ok now_s)
      (is_live : server.table.active b now_s = ok true)
      (marked : server.upkeep.Server.mark inst s (num b.address) .Unlive = ok s') :
      UnmarkLiveRun inst s row s'
  | inactive {sb : Slice server.Binding} {b : server.Binding} {now_s : U64}
      (view : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref s.arenas.bindings = ok sb)
      (at_row : Slice.index_usize sb row = ok b)
      (clock : server.receive.Server.now_s inst s = ok now_s)
      (not_live : server.table.active b now_s = ok false) :
      UnmarkLiveRun inst s row s

theorem UnmarkLiveRun.det {inst : server.Memory M B O D Pl J} {s : server.Server M B O D Pl J}
    {row : Usize} {r1 r2 : server.Server M B O D Pl J}
    (h1 : UnmarkLiveRun inst s row r1) (h2 : UnmarkLiveRun inst s row r2) : r1 = r2 := by
  match h1, h2 with
  | .live (view := v1) (at_row := a1) (marked := m1) ..,
    .live (view := v2) (at_row := a2) (marked := m2) .. =>
    cases Library.ok_inj (v1.symm.trans v2)
    cases Library.ok_inj (a1.symm.trans a2)
    exact Library.ok_inj (m1.symm.trans m2)
  | .live (view := v1) (at_row := a1) (clock := c1) (is_live := l1) ..,
    .inactive (view := v2) (at_row := a2) (clock := c2) (not_live := l2) .. =>
    cases Library.ok_inj (v1.symm.trans v2)
    cases Library.ok_inj (a1.symm.trans a2)
    cases Library.ok_inj (c1.symm.trans c2)
    cases Library.ok_inj (l1.symm.trans l2)
  | .inactive (view := v1) (at_row := a1) (clock := c1) (not_live := l1) ..,
    .live (view := v2) (at_row := a2) (clock := c2) (is_live := l2) .. =>
    cases Library.ok_inj (v1.symm.trans v2)
    cases Library.ok_inj (a1.symm.trans a2)
    cases Library.ok_inj (c1.symm.trans c2)
    cases Library.ok_inj (l1.symm.trans l2)
  | .inactive .., .inactive .. => rfl

/-- The effect lemma of `upkeep::Server::unmark_live`. -/
theorem unmark_live_effect (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (row : Usize) (s' : server.Server M B O D Pl J) :
    server.upkeep.Server.unmark_live inst s row = ok s' ↔ UnmarkLiveRun inst s row s' := by
  unfold server.upkeep.Server.unmark_live
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  constructor
  · intro h
    obtain ⟨sb, hv, h⟩ := Library.bind_eq_ok.1 h
    obtain ⟨b, hb, h⟩ := Library.bind_eq_ok.1 h
    obtain ⟨ns, hns, h⟩ := Library.bind_eq_ok.1 h
    obtain ⟨act, hact, h⟩ := Library.bind_eq_ok.1 h
    cases act with
    | true => exact .live hv hb hns hact h
    | false =>
      cases Library.ok_inj h
      exact .inactive hv hb hns hact
  · intro hr
    match hr with
    | .live (view := hv) (at_row := hb) (clock := hns) (is_live := hact) (marked := hm) .. =>
      rw [hv, bind_ok, hb, bind_ok, hns, bind_ok, hact, bind_ok]; exact hm
    | .inactive (view := hv) (at_row := hb) (clock := hns) (not_live := hact) .. =>
      rw [hv, bind_ok, hb, bind_ok, hns, bind_ok, hact, bind_ok]; rfl

end DhcpServerUpkeep
