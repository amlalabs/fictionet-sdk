import FictionetEngineDhcp.Groups.server_quota_same_hardware_loop
import Library
import FictionetEngineDhcp.Groups.server_acknowledge_State_lease_within_quota
import FictionetEngineDhcp.Groups.server_quota_State_leases_room

/-! # `acknowledge::State::lease_within_quota`, the one place proofs read it

`lease_within_quota pool key row hw`: `true` when `row` is a live lease of the
client, else `leases_room pool key hw`.

Form: three outcomes (`no_row`, `live`, `inactive`). `lease_within_quota_effect`
states a run as `LeaseWithinQuotaRun` and is the only proof that unfolds
`server.acknowledge.State.lease_within_quota`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `acknowledge::State::lease_within_quota`. -/
inductive LeaseWithinQuotaRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (pool : Usize) (key : server.Key) (row : Option Usize) (hw : server.Hardware) : Bool → Prop
  | no_row {r : Bool}
      (absent : row = none)
      (room : server.quota.State.leases_room inst s config pool key hw = ok r) :
      LeaseWithinQuotaRun inst s config pool key row hw r
  | live {j : Usize} {b : server.Binding} {now_s : U64}
      (at_row : row = some j)
      (binding : server.receive.State.row inst s j = ok b)
      (clock : server.receive.State.now_s inst s = ok now_s)
      (is_live : server.table.active b now_s = ok true) :
      LeaseWithinQuotaRun inst s config pool key row hw true
  | inactive {j : Usize} {b : server.Binding} {now_s : U64} {r : Bool}
      (at_row : row = some j)
      (binding : server.receive.State.row inst s j = ok b)
      (clock : server.receive.State.now_s inst s = ok now_s)
      (not_live : server.table.active b now_s = ok false)
      (room : server.quota.State.leases_room inst s config pool key hw = ok r) :
      LeaseWithinQuotaRun inst s config pool key row hw r

theorem LeaseWithinQuotaRun.det {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    {s : server.State M B O D Pl J Po Va Pa Cl Cs Su} {config : server.config.Config} {pool : Usize}
        {key : server.Key}
    {row : Option Usize} {hw : server.Hardware} {a b : Bool}
    (ha : LeaseWithinQuotaRun inst s config pool key row hw a)
    (hb : LeaseWithinQuotaRun inst s config pool key row hw b) : a = b := by
  match ha, hb with
  | .no_row (room := r1) .., .no_row (room := r2) .. =>
    exact Library.ok_inj (r1.symm.trans r2)
  | .no_row (absent := h1) .., .live (at_row := h2) .. =>
    cases h1.symm.trans h2
  | .no_row (absent := h1) .., .inactive (at_row := h2) .. =>
    cases h1.symm.trans h2
  | .live (at_row := h1) .., .no_row (absent := h2) .. =>
    cases h1.symm.trans h2
  | .live .., .live .. => rfl
  | .live (at_row := h1) (binding := b1) (clock := c1) (is_live := l1) ..,
    .inactive (at_row := h2) (binding := b2) (clock := c2) (not_live := l2) .. =>
    cases Option.some.inj (h1.symm.trans h2)
    cases Library.ok_inj (b1.symm.trans b2)
    cases Library.ok_inj (c1.symm.trans c2)
    cases Library.ok_inj (l1.symm.trans l2)
  | .inactive (at_row := h1) .., .no_row (absent := h2) .. =>
    cases h1.symm.trans h2
  | .inactive (at_row := h1) (binding := b1) (clock := c1) (not_live := l1) ..,
    .live (at_row := h2) (binding := b2) (clock := c2) (is_live := l2) .. =>
    cases Option.some.inj (h1.symm.trans h2)
    cases Library.ok_inj (b1.symm.trans b2)
    cases Library.ok_inj (c1.symm.trans c2)
    cases Library.ok_inj (l1.symm.trans l2)
  | .inactive (room := r1) .., .inactive (room := r2) .. =>
    exact Library.ok_inj (r1.symm.trans r2)

/-- The effect lemma of `acknowledge::State::lease_within_quota`. -/
theorem lease_within_quota_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config) (pool : Usize)
        (key : server.Key)
    (row : Option Usize) (hw : server.Hardware) (r : Bool) :
    server.acknowledge.State.lease_within_quota inst s config pool key row hw = ok r ↔
      LeaseWithinQuotaRun inst s config pool key row hw r := by
  unfold server.acknowledge.State.lease_within_quota
  constructor
  · intro h
    cases row with
    | none => exact .no_row rfl h
    | some j =>
      obtain ⟨b, hb, h⟩ := Library.bind_eq_ok.1 h
      obtain ⟨ns, hns, h⟩ := Library.bind_eq_ok.1 h
      obtain ⟨act, hact, h⟩ := Library.bind_eq_ok.1 h
      cases act with
      | true =>
        cases Library.ok_inj h
        exact .live rfl hb hns hact
      | false =>
        exact .inactive rfl hb hns hact h
  · intro hr
    match hr with
    | .no_row (absent := h) (room := hroom) .. => subst h; exact hroom
    | .live (at_row := h) (binding := hb) (clock := hns) (is_live := hact) .. =>
      subst h; simp [hb, hns, hact]
    | .inactive (at_row := h) (binding := hb) (clock := hns) (not_live := hact)
        (room := hroom) .. =>
      subst h; simp [hb, hns, hact, hroom]

end DhcpServerAck
