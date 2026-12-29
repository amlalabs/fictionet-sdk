import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Lemmas.BareIp.FrameTactic
import LinkLayer.Top.Form.BareIp.Rel
import LinkLayer.Top.Form.DisabledV6.Clock
import LinkLayer.Top.Form.Ethernet.Clock
import LinkLayer.Top.ReceiveLimit

/-! # `set_receive_limit` keeps the relations of the link

They say nothing of the limit, so what they give holds of a link with any. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkLayerState

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s s' : lm.State} {limit : Usize} {clock : U64}
  {l : List LinkConfigEv} {h : LinkCrossed}

private theorem stateInv_limit {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (limit : Usize) : StateInv c { s with receive_limit := limit } q :=
  LinkStateFrame.inv_frame inv [.receiveLimit] [] (by frame_same) (by frame_same) (by state_frame_rest)

private theorem written (ran : Link.set_receive_limit lm.mem s limit = ok s') :
    { s with receive_limit := limit } = s' :=
  Library.ok_inj ((LinkLayerTop.set_receive_limit_eq lm.mem s limit).symm.trans ran)

/-- Ethernet with IPv6. -/
theorem LinkConfigRel.set_receive_limit_step (rel : LinkConfigRel c₀ s l h)
    (ran : Link.set_receive_limit lm.mem s limit = ok s') : LinkConfigRel c₀ s' l h := by
  obtain rfl := written ran
  obtain ⟨cs, body⟩ := rel
  exact ⟨cs, { body with inv := stateInv_limit body.inv limit }⟩

/-- Ethernet with IPv6 off. -/
theorem DisabledV6EthConfigRel.set_receive_limit_step (rel : DisabledV6EthConfigRel c₀ s l h)
    (ran : Link.set_receive_limit lm.mem s limit = ok s') : DisabledV6EthConfigRel c₀ s' l h := by
  obtain rfl := written ran
  obtain ⟨cs, body⟩ := rel
  exact ⟨cs, { body with
    inv := disabledV6EthInv_frame body.inv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (stateInv_limit body.inv.shadow limit) body.inv.cap }⟩

/-- Bare IP. -/
theorem BareIpLogRel.set_receive_limit_step {ahead : Prop} (rel : BareIpLogRel ahead c₀ s l h)
    (ran : Link.set_receive_limit lm.mem s limit = ok s') : BareIpLogRel ahead c₀ s' l h := by
  obtain rfl := written ran
  obtain ⟨cs, body⟩ := rel
  exact ⟨cs, { body with
    inv := LinkBareIpFrame.inv_frame body.inv [.receiveLimit] [] (by frame_same) (by frame_same)
      (by bare_frame_rest) }⟩

/-- Ethernet with IPv6, the link's clock behind the stack's. -/
theorem LinkClockRel.set_receive_limit_step (rel : LinkClockRel c₀ s clock l h)
    (ran : Link.set_receive_limit lm.mem s limit = ok s') : LinkClockRel c₀ s' clock l h := by
  obtain rfl := written ran
  obtain ⟨cs, body⟩ := rel
  exact ⟨cs, body.clock_le, { body.at_target with inv := stateInv_limit body.at_target.inv limit }⟩

/-- Ethernet with IPv6 off, the link's clock behind the stack's. -/
theorem DisabledV6EthClockRel.set_receive_limit_step (rel : DisabledV6EthClockRel c₀ s clock l h)
    (ran : Link.set_receive_limit lm.mem s limit = ok s') : DisabledV6EthClockRel c₀ s' clock l h := by
  obtain rfl := written ran
  exact ⟨rel.clock_le, rel.at_target.set_receive_limit_step (LinkLayerTop.set_receive_limit_eq lm.mem _ limit)⟩

#print axioms LinkConfigRel.set_receive_limit_step
#print axioms DisabledV6EthConfigRel.set_receive_limit_step
#print axioms BareIpLogRel.set_receive_limit_step
#print axioms LinkClockRel.set_receive_limit_step
#print axioms DisabledV6EthClockRel.set_receive_limit_step

end LinkLayerForm
