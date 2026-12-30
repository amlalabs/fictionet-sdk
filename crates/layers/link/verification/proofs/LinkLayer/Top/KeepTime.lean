import LinkLayer.Top.Form.DisabledV6.Clock
import LinkLayer.Top.Form.Ethernet.Clock

/-! # A learned ARP pair is kept for some time -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerDisabledV6Eth

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory} {c : _root_.Link.Calls.Config} {s : lm.State} {t : U64}
  {l : List LinkConfigEv} {h : LinkCrossed}

private theorem stateInv_keeps {c q} (inv : StateInv c s q) : 0 < s.keep_ms.val := by
  rw [inv.keep_ms_eq, KEEP_MS]; decide

/-- Ethernet with IPv6. -/
theorem LinkClockRel.keeps (rel : LinkClockRel c s t l h) : 0 < s.keep_ms.val := by
  obtain ⟨_, body⟩ := rel
  exact (stateInv_keeps body.at_target.inv :)

/-- Ethernet without IPv6. -/
theorem DisabledV6EthClockRel.keeps (rel : DisabledV6EthClockRel c s t l h) : 0 < s.keep_ms.val := by
  obtain ⟨_, _, body⟩ := rel
  exact (stateInv_keeps body.inv.shadow :)

end LinkLayerForm
