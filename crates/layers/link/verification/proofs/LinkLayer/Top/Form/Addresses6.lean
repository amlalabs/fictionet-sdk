import LinkLayer.Top.Address6
import LinkLayer.Top.Form.BareIp.Rel
import LinkLayer.Top.Form.DisabledV6.Rel
import LinkLayer.Top.Form.Ethernet.Clock

/-! # The IPv6 addresses a link holds are four or fewer, none of them twice

So it is at every state of the link's form, for each kind of link, and `Nd::own_place` then answers. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkAddress6

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}

/-- The IPv6 addresses of a link: four or fewer, none of them twice. -/
structure Addresses6Fit (s : lm.State) : Prop where
  few : s.nd.own_len.val ≤ 4
  once : ((held6 s).map nd.Own.address).Nodup

theorem LinkClockRel.addresses6_fit {t : U64} (rel : LinkClockRel c₀ s t l h) : Addresses6Fit s :=
  let ⟨_, body⟩ := rel; ⟨body.at_target.inv.own_len_le, body.at_target.inv.own_nodup⟩

theorem DisabledV6EthConfigRel.no_address6 (rel : DisabledV6EthConfigRel c₀ s l h) : s.nd.own_len = 0#usize :=
  let ⟨_, body⟩ := rel; body.inv.nd_empty.own_len_zero

theorem DisabledV6EthConfigRel.addresses6_fit (rel : DisabledV6EthConfigRel c₀ s l h) : Addresses6Fit s where
  few := by simp [rel.no_address6]
  once := by simp [held6, rel.no_address6]

theorem BareIpLogRel.addresses6_fit {ahead : Prop} (rel : BareIpLogRel ahead c₀ s l h) : Addresses6Fit s :=
  let ⟨_, body⟩ := rel; ⟨body.inv.own_len_le, body.inv.own_nodup⟩

/-- A search for an address among them answers. -/
theorem Addresses6Fit.own_place_answers (fit : Addresses6Fit s) (address : U128) :
    ∃ place, nd.Nd.own_place lm.mem s.nd address = ok place :=
  (LinkLayerNdCore.own_place_spec s.nd address fit.few).imp fun _ found => found.run

#print axioms LinkClockRel.addresses6_fit
#print axioms DisabledV6EthConfigRel.addresses6_fit
#print axioms BareIpLogRel.addresses6_fit
#print axioms Addresses6Fit.own_place_answers

end LinkLayerForm
