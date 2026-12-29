import LinkLayer.Top.Form.BareIp.Rel
import LinkLayer.Top.Form.DisabledV6.Clock
import LinkLayer.Top.Form.Ethernet.Clock

/-! # The `bareIp` flag of each evolving Link relation

The three evolving Link relations fix `c₀.bareIp`: `true` on a bare IP link and `false` on
Ethernet (with or without IPv6). -/

open Aeneas Aeneas.Std
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- A bare IP link relation fixes `c₀.bareIp = true`. -/
theorem BareIpLogRel.bareIp_true {ahead : Prop} {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpLogRel ahead c₀ s l h) : c₀.bareIp = true := by
  obtain ⟨_, body⟩ := rel
  exact body.inv.bareIp_true

/-- An IPv6-capable Ethernet link relation fixes `c₀.bareIp = false`. -/
theorem LinkConfigRel.bareIp_false {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkConfigRel c₀ s l h) : c₀.bareIp = false := by
  obtain ⟨_, body⟩ := rel
  exact body.inv.bareIp_false

/-- An IPv6-disabled Ethernet link relation fixes `c₀.bareIp = false`. -/
theorem DisabledV6EthConfigRel.bareIp_false {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : DisabledV6EthConfigRel c₀ s l h) : c₀.bareIp = false := by
  obtain ⟨_, body⟩ := rel
  exact body.inv.shadow.bareIp_false

/-- A staged IPv6-capable Ethernet link relation fixes `c₀.bareIp = false`. -/
theorem LinkClockRel.bareIp_false {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {t : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s t l h) : c₀.bareIp = false := by
  obtain ⟨_, body⟩ := rel
  exact body.at_target.inv.bareIp_false

/-- A staged IPv6-disabled Ethernet link relation fixes `c₀.bareIp = false`. -/
theorem DisabledV6EthClockRel.bareIp_false {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {t : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : DisabledV6EthClockRel c₀ s t l h) : c₀.bareIp = false :=
  rel.at_target.bareIp_false

#print axioms BareIpLogRel.bareIp_true
#print axioms LinkConfigRel.bareIp_false
#print axioms DisabledV6EthConfigRel.bareIp_false
#print axioms LinkClockRel.bareIp_false
#print axioms DisabledV6EthClockRel.bareIp_false

end LinkLayerForm
