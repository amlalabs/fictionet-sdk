import FictionetEngineDhcp.Groups.server_upkeep_held_offer_loop
import Library
import FictionetEngineDhcp.Groups.server_upkeep_State_own_offer

/-! # `upkeep::State::own_offer`, the one place proofs read it

`own_offer pool key`: reads `self.offers` and calls `held_offer`.

Form: one outcome (`searched`). `own_offer_effect` states a run as
`OwnOfferRun` and is the only proof that unfolds
`server.upkeep.State.own_offer`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerUpkeep

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `upkeep::State::own_offer`. -/
inductive OwnOfferRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (pool : Usize) (key : server.Key) : Option U32 → Prop
  | searched {rows : Slice server.Offer} {r : Option U32}
      (view : inst.coreconvertAsRefSelf_OffersSliceOfferInst.as_ref s.offers = ok rows)
      (found : server.upkeep.held_offer rows s.offers_len s.now_ms pool key = ok r) :
      OwnOfferRun inst s pool key r

theorem OwnOfferRun.det {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    {s : server.State M B O D Pl J Po Va Pa Cl Cs Su}
    {pool : Usize} {key : server.Key} {a b : Option U32}
    (ha : OwnOfferRun inst s pool key a) (hb : OwnOfferRun inst s pool key b) : a = b := by
  match ha, hb with
  | .searched (view := v1) (found := f1) .., .searched (view := v2) (found := f2) .. =>
    cases Library.ok_inj (v1.symm.trans v2)
    exact Library.ok_inj (f1.symm.trans f2)

/-- The effect lemma of `upkeep::State::own_offer`. -/
theorem own_offer_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (pool : Usize) (key : server.Key) (r : Option U32) :
    server.upkeep.State.own_offer inst s pool key = ok r ↔ OwnOfferRun inst s pool key r := by
  unfold server.upkeep.State.own_offer
  constructor
  · intro h
    obtain ⟨rows, hv, hf⟩ := Library.bind_eq_ok.1 h
    exact .searched hv hf
  · intro hr
    match hr with
    | .searched (view := hv) (found := hf) .. => rw [hv, bind_ok, hf]

end DhcpServerUpkeep
