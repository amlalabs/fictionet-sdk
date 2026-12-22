import FictionetEngineDhcp.Groups.server_quota_same_hardware_loop
import Library
import FictionetEngineDhcp.Groups.server_quota_Server_leases_room
import FictionetEngineDhcp.Groups.server_quota_other_leases_loop

/-! # `quota::Server::leases_room`, the one place proofs read it

`leases_room pool key hw`: whether `other_leases` is below
`config.hardware_clients_max`.

Form: one outcome (`checked`). `leases_room_effect` states a run as
`LeasesRoomRun` and is the only proof that unfolds
`server.quota.Server.leases_room`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerQuota

variable {M B O D Pl J : Type}

/-- A run of `quota::Server::leases_room`. -/
inductive LeasesRoomRun (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (pool : Usize) (key : server.Key) (hw : server.Hardware) : Bool → Prop
  | checked {rows : Slice server.Binding} {now_s : U64} {count : Usize}
      (view : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref s.arenas.bindings = ok rows)
      (clock : server.receive.Server.now_s inst s = ok now_s)
      (counted : server.quota.other_leases rows s.bindings_len now_s pool key hw = ok count) :
      LeasesRoomRun inst s pool key hw (decide (count < s.config.hardware_clients_max))

theorem LeasesRoomRun.det {inst : server.Memory M B O D Pl J} {s : server.Server M B O D Pl J}
    {pool : Usize} {key : server.Key} {hw : server.Hardware} {a b : Bool}
    (ha : LeasesRoomRun inst s pool key hw a) (hb : LeasesRoomRun inst s pool key hw b) :
    a = b := by
  match ha, hb with
  | .checked (view := v1) (clock := clk1) (counted := c1) ..,
    .checked (view := v2) (clock := clk2) (counted := c2) .. =>
    cases Library.ok_inj (v1.symm.trans v2)
    cases Library.ok_inj (clk1.symm.trans clk2)
    cases Library.ok_inj (c1.symm.trans c2)
    rfl

/-- The effect lemma of `quota::Server::leases_room`. -/
theorem leases_room_effect (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (pool : Usize) (key : server.Key) (hw : server.Hardware) (r : Bool) :
    server.quota.Server.leases_room inst s pool key hw = ok r ↔
      LeasesRoomRun inst s pool key hw r := by
  unfold server.quota.Server.leases_room
  constructor
  · intro h
    obtain ⟨rows, hv, h⟩ := Library.bind_eq_ok.1 h
    obtain ⟨ns, hns, h⟩ := Library.bind_eq_ok.1 h
    obtain ⟨cnt, hc, h⟩ := Library.bind_eq_ok.1 h
    cases Library.ok_inj h
    exact .checked hv hns hc
  · intro hr
    match hr with
    | .checked (view := hv) (clock := hns) (counted := hc) .. => simp [hv, hns, hc]

end DhcpServerQuota
