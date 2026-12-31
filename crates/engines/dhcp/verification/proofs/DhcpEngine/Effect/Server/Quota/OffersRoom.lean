import FictionetEngineDhcp.Groups.server_quota_other_offer
import Library
import FictionetEngineDhcp.Groups.server_quota_State_offers_room
import FictionetEngineDhcp.Groups.server_quota_other_offers_loop

/-! # `quota::Server::offers_room`, the one place proofs read it

`offers_room pool key hw`: whether `other_offers` is below
`config.rules.clients_per_hardware`.

Form: one outcome (`checked`). `offers_room_effect` states a run as
`OffersRoomRun` and is the only proof that unfolds
`server.quota.State.offers_room`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerQuota

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `quota::Server::offers_room`. -/
inductive OffersRoomRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (pool : Usize) (key : server.Key) (hw : server.Hardware) : Bool → Prop
  | checked {rows : Slice server.Offer} {count : Usize}
      (view : inst.coreconvertAsRefSelf_OffersSliceOfferInst.as_ref s.offers = ok rows)
      (counted : server.quota.other_offers rows s.offers_len s.now_ms pool key hw = ok count) :
      OffersRoomRun inst s config pool key hw (decide (count < config.rules.clients_per_hardware))

theorem OffersRoomRun.det {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    {s : server.State M B O D Pl J Po Va Pa Cl Cs Su} {config : server.config.Config}
    {pool : Usize} {key : server.Key} {hw : server.Hardware} {a b : Bool}
    (ha : OffersRoomRun inst s config pool key hw a)
        (hb : OffersRoomRun inst s config pool key hw b) :
    a = b := by
  match ha, hb with
  | .checked (view := v1) (counted := c1) .., .checked (view := v2) (counted := c2) .. =>
    cases Library.ok_inj (v1.symm.trans v2)
    cases Library.ok_inj (c1.symm.trans c2)
    rfl

/-- The effect lemma of `quota::Server::offers_room`. -/
theorem offers_room_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (pool : Usize) (key : server.Key) (hw : server.Hardware) (r : Bool) :
    server.quota.State.offers_room inst s config pool key hw = ok r ↔
      OffersRoomRun inst s config pool key hw r := by
  unfold server.quota.State.offers_room
  constructor
  · intro h
    obtain ⟨rows, hv, h⟩ := Library.bind_eq_ok.1 h
    obtain ⟨cnt, hc, h⟩ := Library.bind_eq_ok.1 h
    cases Library.ok_inj h
    exact .checked hv hc
  · intro hr
    match hr with
    | .checked (view := hv) (counted := hc) .. => simp [hv, hc]

end DhcpServerQuota
