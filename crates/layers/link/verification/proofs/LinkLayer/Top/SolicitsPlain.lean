import LinkLayer.Top.Form.DisabledV6.Rel
import LinkLayer.Top.Form.Ethernet.Rel

/-! # A Neighbor Solicitation of the link has the IPv6 header alone before its message

The rules let a host put extension headers there, and leave room for security. -/

open Aeneas Aeneas.Std
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} {t target act opts ip icmp r w}

theorem LinkConfigRel.solicits_plain (rel : LinkConfigRel c₀ s l h)
    (logged : .normal (.ns t target act opts ip icmp r w) ∈ l) : ip.extensionHeaders = [] ∧ ip.securityOverhead = 0 :=
  let ⟨_, body⟩ := rel
  body.plain _ logged

theorem DisabledV6EthConfigRel.solicits_plain (rel : DisabledV6EthConfigRel c₀ s l h)
    (logged : .normal (.ns t target act opts ip icmp r w) ∈ l) : ip.extensionHeaders = [] ∧ ip.securityOverhead = 0 :=
  let ⟨_, body⟩ := rel
  body.plain _ logged

end LinkLayerForm
